"""V109 · naming anything, and necessary information as the source of named ideas.

1. **Anything can be named** (`name_anything`). Objects, quantities, conditions, processes (moves such as "swap two
   entries"), procedures, summaries, invariants and failures all become library entries of the same form:
   name, kind, type, definition, origin, evidence, payoff and a compression score. A named entry can be used again:
   - a named process is a move on objects (it is used to test invariants, and it is available to local search);
   - a named quantity is a function on objects (it is used as a summary, and as an invariant candidate);
   - a named condition is a part of the problem (it is tested for being indispensable).
   Encodings can name sub-terms too: `named("cover", term)` in the term language.

2. **Necessary information** (Daniel's idea; V17–V27):
   - **Sufficient summaries.** A quantity z on objects is sufficient for the question iff the per-object answer
     (valid or not, and the score) is constant on every fibre of z. The test is exact, on all objects of the small
     cases. When it fails, the ambiguity count (conflicting fibres) is the certificate of insufficiency. The cheapest
     sufficient summaries that really compress are named.
   - **Indispensable conditions.** A conjunct of the condition is indispensable iff dropping it changes a small-case
     answer. Redundant conjuncts are reported.
   - **Invariants and monovariants of named processes.** A quantity that a named move never changes (or never
     decreases) on samples is named.

3. **Ranking by compression.** Each named idea gets score = facts it accounts for − size of its definition. The
   library is ordered by this score.
"""
import itertools, random, time
from collections import defaultdict
from . import spaces as SP

# ---------------------------------------------------------------- 1 · naming anything
INFO_LEVEL = {'process': 1, 'procedure': 2, 'law': 2, 'sufficient summary': 4, 'invariant': 4, 'monovariant': 4}

def name_anything(library, name, kind, definition, origin, evidence=None, type=None, facts=0, size=1, payload=None, info=None):
    e = next((x for x in library if x.get('level') == 'name' and x.get('name') == name), None)
    # D6 (V101): a new idea of the same kind from the same origin is accepted only if it strictly improves the best one
    il0 = info if info is not None else INFO_LEVEL.get(kind, 2)
    rivals = [x for x in library if x.get('level') == 'name' and x.get('origin') == origin and x.get('kind') == kind and x is not e]
    if e is None and kind in ('sufficient summary', 'invariant', 'monovariant') and rivals and \
            max(r.get('score', -99) for r in rivals) >= facts - size - il0:
        return None
    if e is None:
        # V112: the score also charges the information the idea uses (1 natural ... 4 specific values)
        il = info if info is not None else INFO_LEVEL.get(kind, 2)
        e = dict(level='name', name=name, kind=kind, definition=definition, origin=origin, evidence=evidence,
                 type=type or kind, facts=facts, size=size, info_level=il, score=facts - size - il, uses=0)
        if payload is not None: e['payload'] = payload
        library.append(e)
    else:
        e['uses'] = e.get('uses', 0) + 1; e['facts'] = max(e.get('facts', 0), facts); e['score'] = e['facts'] - e['size'] - e.get('info_level', 2)
    return e

# ---------------------------------------------------------------- named processes (moves), read off the type of the objects
def processes(S):
    """Named moves on the objects of a space: (name, definition, function x -> list of results)."""
    out = []
    if isinstance(S, SP.Permutations) or isinstance(S, SP.Sequences):
        def swap(x):
            n = len(x); return [tuple(x[k] if k not in (i, j) else (x[j] if k == i else x[i]) for k in range(n)) for i in range(n) for j in range(i + 1, n)]
        out.append(('swap two entries', 'x -> x with the entries at positions i and j exchanged', swap))
        def rot(x): return [tuple(x[1:]) + (x[0],)] if len(x) else []
        out.append(('rotate', 'x -> (x2, ..., xn, x1)', rot))
        def ins(x):
            n = len(x); res = []
            for i in range(n):
                for j in range(n):
                    if i != j: y = list(x); y.insert(j, y.pop(i)); res.append(tuple(y))
            return res
        out.append(('move one entry', 'x -> x with one entry moved to another place (insertion)', ins))
    if isinstance(S, SP.Sequences):
        def change(x):
            return [tuple(x[:i]) + (s,) + tuple(x[i + 1:]) for i in range(len(x)) for s in S.alphabet if s != x[i]]
        out.append(('change one entry', 'x -> x with one entry replaced by another symbol', change))
    if isinstance(S, SP.Functions):
        def flip(x):
            res = []
            for a in S.domain:
                for c in S.codomain:
                    if c != x[a]:
                        d = dict(x.items()); d[a] = c; res.append(SP.FrozenMap(d.items()))
            return res
        out.append(('recolour one point', 'f -> f with the value at one point changed', flip))
    if isinstance(S, SP.Subsets):
        G = S.ground
        def add(x): return [x | {e} for e in G if e not in x] if S.k is None else []
        def rem(x): return [x - {e} for e in x] if S.k is None else []
        def exch(x): return [(x - {a}) | {b} for a in x for b in G if b not in x]
        if S.k is None:
            out.append(('add one element', 'S -> S + {e}', add)); out.append(('remove one element', 'S -> S - {e}', rem))
        out.append(('exchange one element', 'S -> S - {a} + {b}', exch))
    return out

# ---------------------------------------------------------------- candidate quantities (summaries), built from parts and aggregates
def _coords(e):
    return e if isinstance(e, tuple) and all(isinstance(c, int) for c in e) else ((e,) if isinstance(e, int) else None)

def quantities(S):
    """Quantities on objects: an aggregate (count, coordinate sum) of a part of the object, optionally restricted to
    elements whose coordinate sum or one coordinate has a given residue, optionally reduced mod 2 or 3."""
    parts = []
    if isinstance(S, SP.Subsets): parts.append(('S', 'the set', lambda x: list(x)))
    elif isinstance(S, SP.Functions):
        for v in S.codomain: parts.append((f'{v}', f'the points with value {v}', (lambda v: lambda x: [a for a in x if x[a] == v])(v)))
    elif isinstance(S, SP.Permutations):
        # each quantity reads the object itself (its own items, in order), so it applies at every size
        parts.append(('fixed', 'the fixed points', lambda x: [i for i, (y, it) in enumerate(zip(x, sorted(x))) if y == it]))
        parts.append(('exceed', 'the positions i with x[i] > item i', lambda x: [i for i, (y, it) in enumerate(zip(x, sorted(x))) if y > it]))
        parts.append(('inv', 'the inverted pairs', lambda x: [(i, j) for i in range(len(x)) for j in range(i + 1, len(x)) if x[i] > x[j]]))
    elif isinstance(S, SP.Sequences):
        for s in S.alphabet: parts.append((f'{s}', f'the positions holding {s}', (lambda s: lambda x: [i for i, y in enumerate(x) if y == s])(s)))
    out = []
    for pn, pd, pf in parts:
        filters = [('', '', lambda e: True, 0)]
        for m in (2, 3):
            for r in range(m):
                filters.append((f'[sum%{m}={r}]', f' whose coordinate sum is {r} mod {m}', (lambda m, r: lambda e: (_coords(e) is not None and sum(_coords(e)) % m == r))(m, r), 1))
                for j in (0, 1):
                    filters.append((f'[c{j}%{m}={r}]', f' whose coordinate {j} is {r} mod {m}', (lambda m, r, j: lambda e: (_coords(e) is not None and len(_coords(e)) > j and _coords(e)[j] % m == r))(m, r, j), 1))
        for fn, fd, ff, fc in filters:
            for agg, ad, af, ac in [('#', 'the number of', lambda es: len(es), 1), ('sum', 'the coordinate sum of', lambda es: sum(sum(_coords(e)) for e in es if _coords(e) is not None), 2)]:
                for red, rd, rf, rc in [('', '', lambda v: v, 0), (' mod 2', ', mod 2', lambda v: v % 2, 1), (' mod 3', ', mod 3', lambda v: v % 3, 1)]:
                    nm = f'{agg} {pn}{fn}{red}'
                    df = f'{ad} {pd}{fd}{rd}'
                    q = (lambda pf, ff, af, rf: lambda x: rf(af([e for e in pf(x) if ff(e)])))(pf, ff, af, rf)
                    out.append((nm, df, q, 1 + fc + ac + rc))
    return out

# ---------------------------------------------------------------- 2 · necessary information
def _objects(spec, P, cap, deadline):
    S = spec.space(P)
    try: n = S.size()
    except Exception: n = None
    if n is None or n > cap: return None, S
    xs = []
    for x in S:
        if time.time() > deadline: return None, S
        xs.append(x)
    return xs, S

def _value(spec, P, x):
    ok = spec.holds(x, P)
    if spec.kind in ('max', 'min') and ok: return (True, spec.val(x, P))
    return ok

def sufficient_summaries(spec, P, p, deadline, log, cap=20000, library=()):
    """Test quantities (and pairs) for sufficiency on all objects of the small cases. Returns the named summaries."""
    cases = []
    for n in range(1, 12):
        if time.time() > deadline: break
        Q = dict(P, **{p: n})
        try: xs, S = _objects(spec, Q, cap, deadline)
        except Exception: continue
        if xs is None:
            if cases: break
            continue
        if len(xs) < 8: continue
        try: vals = [_value(spec, Q, x) for x in xs]
        except Exception: continue
        if len(set(map(repr, vals))) < 2: continue
        cases.append((n, S, xs, vals))
        if len(cases) >= 3: break
    if not cases:
        log.append('Necessary information: no small case with enough objects and more than one answer'); return []
    rng = random.Random(7)
    gq = generated_quantities(cases[-1][1], spec, library, rng, n=300, sample_objs=cases[0][2][:40])
    qs = [(nm, df, f, size) for nm, df, f, size, _ in gq]; recipes = {nm: rc for nm, df, f, size, rc in gq}
    if not qs: log.append('Necessary information: no quantities are defined for these objects'); return []
    found = []; best_amb = None
    def test(fs):
        amb_total = 0; fib_total = 0; obj_total = 0
        for n, S, xs, vals in cases:
            fib = defaultdict(set)
            try:
                for x, v in zip(xs, vals): fib[tuple(f(x) for f in fs)].add(repr(v))
            except Exception: return None
            amb_total += sum(1 for s in fib.values() if len(s) > 1); fib_total += len(fib); obj_total += len(xs)
        return amb_total, fib_total, obj_total
    singles = []
    for nm, df, f, size in qs:
        if time.time() > deadline: break
        r = test([f])
        if r is None: continue
        amb, fib, obj = r; singles.append((amb, size, nm, df, f))
        if best_amb is None or amb < best_amb[0]: best_amb = (amb, nm)
        if amb == 0 and fib * 4 <= obj: found.append((size, nm, df, fib, obj))
    if not found:
        singles.sort(key=lambda t: (t[0], t[1]))
        for (a1, s1, n1, d1, f1), (a2, s2, n2, d2, f2) in itertools.combinations(singles[:12], 2):
            if time.time() > deadline: break
            r = test([f1, f2])
            if r and r[0] == 0 and r[1] * 4 <= r[2]: found.append((s1 + s2, f'({n1}, {n2})', f'the pair ({d1}; {d2})', r[1], r[2]))
    found.sort()
    sizes = [c[0] for c in cases]
    if found:
        for size, nm, df, fib, obj in found[:3]:
            log.append(f'Necessary information: "{nm}" ({df}) is a sufficient summary on every small case (sizes {sizes}): '
                       f'the answer is constant on each of its {fib} fibres over {obj} objects')
    elif best_amb is not None:
        if library is not None and not isinstance(library, tuple):
            library.append(dict(level='certificate', kind='lost information', origin=spec.name,
                                why=f'least ambiguity {best_amb[0]} on sizes {sizes}: no generated summary keeps the information the answer needs'))
        log.append(f'Necessary information: no quantity in the grammar (or pair) is sufficient on sizes {sizes}; '
                   f'least ambiguity {best_amb[0]} conflicting fibres, for "{best_amb[1]}" (certificate of insufficiency)')
    return [dict(name=nm, definition=df, fibres=fib, objects=obj, size=size, sizes=sizes, recipe=recipes.get(nm)) for size, nm, df, fib, obj in found[:3]]

def _conj(t):
    return _conj(t.args[0]) + _conj(t.args[1]) if t.op == 'and' else [t]

def _conjunct_paths(t, depth=2, path=()):
    """Positions of conjuncts: the top-level ones and, recursively (V17: obligations of lemmas), the conjuncts inside
    the bodies of quantifiers, to the given depth."""
    out = []
    def chain(u, pth):
        if u.op == 'and': chain(u.args[0], pth + (0,)); chain(u.args[1], pth + (1,))
        else:
            out.append((pth, u))
            if depth > 1 and u.op in ('forall', 'exists') and len(u.args) >= 3:
                out.extend((p_, v) for p_, v in _conjunct_paths(u.args[2], depth - 1, pth + (2,)) if p_ != pth + (2,))
            if depth > 1 and u.op == 'not' and u.args[0].op in ('forall', 'exists'):
                pass
    chain(t, path)
    return out

def _replace(t, path, new):
    from . import terms as TM
    if not path: return new
    args = list(t.args); args[path[0]] = _replace(args[path[0]], path[1:], new)
    return TM.Node(t.op, *args)

def indispensable_conditions(spec, P, p, deadline, log, cap=20000):
    """Replace each conjunct (top level, and inside quantifier bodies) by true; it is indispensable iff some small-case
    answer changes. Results hold at the sizes tested."""
    from . import terms as TM
    if getattr(spec, 'cond_term', None) is None: return []
    paths = [(pth, c) for pth, c in _conjunct_paths(spec.cond_term) if pth]
    if not paths: return []
    sizes = []
    for n in range(1, 10):
        if time.time() > deadline: break
        Q = dict(P, **{p: n})
        try: xs, S = _objects(spec, Q, cap, deadline)
        except Exception: continue
        if xs: sizes.append((n, Q, xs))
        if len(sizes) >= 3: break
    if not sizes: return []
    def answer(okf, Q, xs):
        good = [x for x in xs if okf(x)]
        if spec.kind == 'count': return len(good)
        if spec.kind in ('max', 'min'):
            vs = [spec.val(x, Q) for x in good]; return (max(vs) if spec.kind == 'max' else min(vs)) if vs else None
        return bool(good)
    out = []; vn = spec.var_name; TRUE = TM.Node('const', True)
    base = {n: answer(lambda x: spec.holds(x, Q), Q, xs) for n, Q, xs in sizes}
    for pth, c in paths:
        if time.time() > deadline: break
        try: f = TM.fast(_replace(spec.cond_term, pth, TRUE))
        except Exception: continue
        changed = False
        for n, Q, xs in sizes:
            try: a1 = answer(lambda x: bool(f(dict(Q, **{vn: x}))), Q, xs)
            except Exception: changed = None; break
            if base[n] != a1: changed = True; break
        if changed is None: continue
        out.append(dict(conjunct=TM.show(c)[:120], indispensable=changed, depth=sum(1 for i in pth if i == 2) + 1))
    if out:
        ind = [o for o in out if o['indispensable']]; red = [o['conjunct'] for o in out if not o['indispensable']]
        log.append(f'Necessary information: {len(ind)} of {len(out)} conditions (top level and inside quantifiers) are indispensable on sizes '
                   f'{[s[0] for s in sizes]}' + (f'; redundant there: {"; ".join(red)[:300]}' if red else ''))
    return out

def variants(spec, P, p, deadline, library, log):
    """A self-generated curriculum: each indispensable top-level conjunct is dropped in turn, giving related problems.
    The variants are analysed like the problem (sufficient summaries), so named ideas get more instances; what they
    name is stored with the variant as its origin."""
    from . import terms as TM
    import copy
    if getattr(spec, 'cond_term', None) is None: return
    tops = [(pth, c) for pth, c in _conjunct_paths(spec.cond_term, depth=1) if pth]
    TRUE = TM.Node('const', True); n_named = 0
    for pth, c in tops[:3]:
        if time.time() > deadline: break
        v = copy.copy(spec)
        v.cond_term = _replace(spec.cond_term, pth, TRUE); f = TM.fast(v.cond_term); vn = spec.var_name
        v.ok = lambda x, f=f, vn=vn, **Pq: bool(f(dict(Pq, **{vn: x})))
        v.holds = lambda x, Pq, f=f, vn=vn: bool(f(dict(Pq, **{vn: x})))
        v.name = f'{spec.name}~drop[{TM.show(c)[:40]}]'
        vlog = []
        for sm in sufficient_summaries(v, P, p, min(deadline, time.time() + (deadline - time.time()) / 2), vlog, library=library):
            name_anything(library, f'{v.name}: summary {sm["name"]}', 'sufficient summary', sm['definition'], origin=v.name,
                          evidence=f'variant of {spec.name}; constant on {sm["fibres"]} fibres', type='Func(object, value)',
                          facts=sm['objects'] // max(1, sm['fibres']), size=sm['size'], payload=dict(recipe=sm.get('recipe'), param=p))
            n_named += 1
    if tops: log.append(f'Curriculum: {min(3, len(tops))} variants (one condition dropped each) analysed; {n_named} summaries named on them')

def invariants(spec, P, p, deadline, log, samples=150, library=()):
    """Quantities that a named process never changes (invariant) or never decreases (monovariant), on samples of
    valid objects. A quantity that is constant over all objects is not counted."""
    rng = random.Random(3)
    Q = None
    for n in (6, 5, 4, 3):
        Qc = dict(P, **{p: n})
        try:
            S = spec.space(Qc); S.sample(rng); Q = Qc; break
        except Exception: continue
    if Q is None: return []
    moves = processes(S)
    if not moves: return []
    xs = []
    for _ in range(samples * 20):
        if time.time() > deadline or len(xs) >= samples: break
        x = S.sample(rng)
        try:
            if spec.holds(x, Q): xs.append(x)
        except Exception: pass
    if len(xs) < 10: xs = [S.sample(rng) for _ in range(samples)]
    arb = [S.sample(rng) for _ in range(40)]
    gq = generated_quantities(S, spec, library, random.Random(11), n=200, sample_objs=xs[:30])
    qs = [(nm, df, f, size) for nm, df, f, size, _ in gq]; recipes = {nm: rc for nm, df, f, size, rc in gq}
    if not qs: return []
    def structural(mf, qf, mono):
        # a quantity the move preserves on arbitrary objects is a property of the move, not of the problem: skip it
        for x in arb:
            a = qf(x); ys = mf(x)
            for y in (rng.sample(ys, 10) if len(ys) > 10 else ys):
                b = qf(y)
                if (b != a) if not mono else (b < a): return False
        return True
    found = []
    for mn, md, mf in moves:
        for qn, qd, qf, size in qs:
            if time.time() > deadline: break
            try:
                vals = {qf(x) for x in xs}
                if len(vals) < 2: continue
                inv = True; mono = True; seen = 0
                for x in xs[:60]:
                    a = qf(x); ys = mf(x)
                    for y in (rng.sample(ys, 20) if len(ys) > 20 else ys):
                        b = qf(y); seen += 1
                        if b != a: inv = False
                        if b < a: mono = False
                    if not inv and not mono: break
                if seen and (inv or mono) and not structural(mf, qf, not inv):
                    found.append((size, 'invariant' if inv else 'monovariant', mn, md, qn, qd, seen))
            except Exception:
                continue
    found.sort()
    for size, kind, mn, md, qn, qd, seen in found[:4]:
        log.append(f'Named {kind}: "{qn}" ({qd}) is {"unchanged" if kind == "invariant" else "never decreased"} by the named process '
                   f'"{mn}" ({md}) on {seen} sampled moves')
    return [dict(kind=k, process=mn, quantity=qn, definition=qd, checks=seen, size=size, recipe=recipes.get(qn)) for size, k, mn, md, qn, qd, seen in found[:4]]

def stage(spec, P, deadline, library, log):
    """Run the necessary-information analysis for each numeric constant; name what it finds."""
    if spec.kind not in ('count', 'max', 'min', 'exists', 'forall'): return
    nps = spec.numeric_params()
    if not nps: return
    p = nps[0]; t0 = time.time(); share = (deadline - t0) / 3
    try: S0 = spec.space(spec.params)
    except Exception: return
    for nm, md, mf in processes(S0):
        name_anything(library, f'process: {nm}', 'process', md, origin=f'the type of the objects in {spec.name}', type='Op(object -> object)', size=1)
    for s in sufficient_summaries(spec, P, p, t0 + share, log, library=library):
        name_anything(library, f'{spec.name}: summary {s["name"]}', 'sufficient summary', s['definition'], origin=spec.name,
                      evidence=f'answer constant on all {s["fibres"]} fibres over {s["objects"]} objects (sizes {s["sizes"]})',
                      type='Func(object, value)', facts=s['objects'] // max(1, s['fibres']), size=s['size'],
                      payload=dict(recipe=s.get('recipe'), param=p))
    for c in indispensable_conditions(spec, P, p, t0 + 2 * share, log):
        name_anything(library, f'{spec.name}: condition {c["conjunct"][:60]}', 'indispensable condition' if c['indispensable'] else 'redundant condition',
                      c['conjunct'], origin=spec.name, type='Bool', size=1, facts=1 if c['indispensable'] else 0)
    try:
        from .symmetry import find_symmetries
        sums = [e for e in library if e.get('level') == 'name' and e.get('origin') == spec.name and e.get('kind') == 'sufficient summary'
                and isinstance(e.get('payload'), dict) and e['payload'].get('recipe')]
        if sums:
            for n in (5, 4, 3):
                Qs = dict(P, **{p: n}); Ssm = spec.space(Qs)
                syms = find_symmetries(spec, Qs, Ssm, random.Random(2))
                if syms: break
            for e in sums[:3]:
                q = quantity_from_recipe(Ssm, spec, e['payload']['recipe'])
                if q is None: continue
                from .symmetry import _apply
                xs = [Ssm.sample(random.Random(i)) for i in range(40)]
                inv = [nm for nm, mp in syms if all(q(x) == q(_apply(mp, x, Ssm)) for x in xs)]
                e['invariant_under'] = inv
                log.append(f'Representation: the summary "{e["definition"][:60]}" is unchanged by {inv if inv else "none"} of the problem\'s symmetries')
    except Exception:
        pass
    try: variants(spec, P, p, t0 + 2.5 * share, library, log)
    except Exception as e: log.append(f'Curriculum: stopped ({e!r})'[:120])
    for v in invariants(spec, P, p, deadline, log, library=library):
        name_anything(library, f'{spec.name}: {v["kind"]} {v["quantity"]} under {v["process"]}', v['kind'], f'{v["definition"]} under {v["process"]}',
                      origin=spec.name, evidence=f'{v["checks"]} sampled moves', type='Func(object, value)', facts=v['checks'] // 20, size=v['size'],
                      payload=dict(recipe=v.get('recipe')))


# ---------------------------------------------------------------- V110: quantities by random composition (replaces the fixed grammar)
def _parts(S):
    """How to read the parts of an object of this type (the declared core: what an object is made of)."""
    if isinstance(S, SP.Subsets): return [('S', 'the set', lambda x: list(x))]
    if isinstance(S, SP.Functions):
        return [(f'{v}', f'the points with value {v}', (lambda v: lambda x: [a for a in x if x[a] == v])(v)) for v in S.codomain]
    if isinstance(S, SP.Permutations):
        return [('fixed', 'the fixed points', lambda x: [i for i, (y, it) in enumerate(zip(x, sorted(x))) if y == it]),
                ('exceed', 'the positions where the entry exceeds its place', lambda x: [i for i, (y, it) in enumerate(zip(x, sorted(x))) if y > it]),
                ('inv', 'the inverted pairs', lambda x: [(i, j) for i in range(len(x)) for j in range(i + 1, len(x)) if x[i] > x[j]]),
                ('entries', 'the entries as (place, value)', lambda x: [(i + 1, y) for i, y in enumerate(x)])]
    if isinstance(S, SP.Sequences):
        return [(f'{a}', f'the positions holding {a}', (lambda a: lambda x: [i for i, y in enumerate(x) if y == a])(a)) for a in S.alphabet]
    return []

def _problem_constants(spec):
    """Numbers the problem itself uses (its constants and the literals in its condition): moduli and thresholds are
    drawn from these, so the quantities are made of the problem's own material."""
    from . import terms as TM
    cs = {v for v in spec.params.values() if isinstance(v, int) and 2 <= v <= 12}
    t = getattr(spec, 'cond_term', None)
    if t is not None:
        for u in TM.walk(t):
            if u.op == 'const' and isinstance(u.args[0], int) and not isinstance(u.args[0], bool) and 2 <= u.args[0] <= 12: cs.add(u.args[0])
    return sorted(cs | {2, 3})

def _atom(rng, consts):
    """A random predicate on an element's coordinates."""
    kind = rng.choice(['res', 'res', 'eq', 'lt', 'sumres', 'diffres'])
    m = rng.choice(consts); r = rng.randrange(m); j, k = rng.sample([0, 1], 2)
    if kind == 'res': return (f'c{j}%{m}={r}', f'coordinate {j} is {r} mod {m}', lambda c: len(c) > j and c[j] % m == r)
    if kind == 'sumres': return (f'sum%{m}={r}', f'the coordinate sum is {r} mod {m}', lambda c: sum(c) % m == r)
    if kind == 'diffres': return (f'diff%{m}={r}', f'coordinate 0 minus coordinate 1 is {r} mod {m}', lambda c: len(c) > 1 and (c[0] - c[1]) % m == r)
    if kind == 'eq': return ('c0=c1', 'the two coordinates are equal', lambda c: len(c) > 1 and c[0] == c[1])
    return ('c0<c1', 'coordinate 0 is below coordinate 1', lambda c: len(c) > 1 and c[0] < c[1])

AGGS = [('#', 'the number of', lambda cs: len(cs)), ('sum', 'the coordinate sum of', lambda cs: sum(sum(c) for c in cs)),
        ('max', 'the largest coordinate among', lambda cs: max((max(c) for c in cs), default=0)),
        ('min', 'the smallest coordinate among', lambda cs: min((min(c) for c in cs), default=0))]

def generated_quantities(S, spec, library, rng, n=300, sample_objs=()):
    """Quantities by random typed composition: part -> up to two random atoms -> aggregate -> optional reduction.
    Choices are weighted by what paid before: recipes of named summaries and invariants in the library are reused
    and mutated. Duplicates (same values on sample objects) are dropped. Labels are generated (q1, q2, ...)."""
    parts = _parts(S)
    if not parts: return []
    consts = _problem_constants(spec)
    paid = [e['payload'] for e in library if e.get('level') == 'name' and e.get('kind') in ('sufficient summary', 'invariant', 'monovariant')
            and isinstance(e.get('payload'), dict) and e['payload'].get('recipe')]
    out = []; seen = set()
    def make(recipe):
        pi, atoms, ai, red = recipe
        if pi >= len(parts): return None
        pn, pd, pf = parts[pi]; an, ad, af = AGGS[ai]
        preds = []
        for (kind_seed, m, r, j, k) in atoms:
            rr = random.Random(kind_seed); preds.append(_atom(rr, consts))
        def q(x, pf=pf, preds=preds, af=af, red=red):
            cs = [c for c in (_coords(e) for e in pf(x)) if c is not None and all(p[2](c) for p in preds)]
            v = af(cs); return v % red if red else v
        desc = f'{ad} {pd}' + ''.join(f' where {p[1]}' for p in preds) + (f', mod {red}' if red else '')
        size = 1 + len(preds) + (1 if red else 0) + (ai > 0)
        return desc, q, size
    generated_quantities.make = make
    tries = 0
    while len(out) < n and tries < n * 4:
        tries += 1
        if paid and rng.random() < 0.3:                      # reuse and mutate what paid before
            base = rng.choice(paid)['recipe']; pi, atoms, ai, red = base[0], list(map(tuple, base[1])), base[2], base[3]
            if rng.random() < 0.5: red = rng.choice([0] + consts)
            else: atoms = atoms[:1] + [(rng.randrange(10 ** 6), 0, 0, 0, 0)]
            recipe = (pi, tuple(atoms), ai, red)
        else:
            na = rng.choice([0, 0, 1, 1, 2])
            recipe = (rng.randrange(len(parts)), tuple((rng.randrange(10 ** 6), 0, 0, 0, 0) for _ in range(na)),
                      rng.choice([0, 0, 0, 1, 2, 3]), rng.choice([0, 0, 0] + consts))
        m = make(recipe)
        if m is None: continue
        desc, q, size = m
        try: sig = tuple(q(x) for x in sample_objs)
        except Exception: continue
        if sig in seen: continue
        seen.add(sig)
        out.append((f'q{len(out) + 1}', desc, q, size, recipe))
    return out


def quantity_from_recipe(S, spec, recipe):
    """Rebuild a named quantity from its stored recipe (a name is reusable: its definition is data)."""
    generated_quantities(S, spec, [], random.Random(0), n=0)
    pi, atoms, ai, red = recipe[0], tuple(map(tuple, recipe[1])), recipe[2], recipe[3]
    m = generated_quantities.make((pi, atoms, ai, red))
    return m[1] if m else None
