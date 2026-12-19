"""V114 · constructions that meet obligations. Each is a composition of verbs, with an exact test.

attempt(name, ctx, ob, reg, deadline) -> dict(ok=bool, note=str, cand=optional candidate, adopt=optional callable)
ctx: spec, P, answer(Q, seconds), log list, library, and hooks the run provides (set_counter).
"""
import random, time
from . import terms as TM

def _data(reg, kind):
    ws = reg.get(kind)
    return ws[-1]['data'] if ws else {}

# ---------------------------------------------------------------- keys that group positions into classes
def _positions(spec, Q):
    c = spec.cond_term
    if c is None or c.op != 'forall': return None
    try: return list(TM.fast(c.args[1])(dict(Q)))
    except Exception: return None

def key_classes(spec, Q, key):
    """group (level 2) the positions of the problem at constants Q by a key; returns {class: number of positions}."""
    pos = _positions(spec, Q)
    if pos is None: return None
    if key == 'local type':
        from .partition import local_types
        return local_types(pos)
    if key == 'interaction degree':
        from .partition import Counter
        try: c = Counter(spec, Q, time.time() + 5)
        except Exception: return None
        out = {}
        for (body, env), rel in zip(c.cons, c.rel):
            out[len(rel)] = out.get(len(rel), 0) + 1
        return out
    if key == 'coordinate parities':
        out = {}
        for q in pos:
            if not (isinstance(q, tuple) and all(isinstance(t, int) for t in q)): return None
            k = tuple(t % 2 for t in q); out[k] = out.get(k, 0) + 1
        return out
    if key == 'parities and border':
        if not pos or not all(isinstance(q, tuple) and len(q) == 2 for q in pos): return None
        lo0 = min(q[0] for q in pos); hi0 = max(q[0] for q in pos); lo1 = min(q[1] for q in pos); hi1 = max(q[1] for q in pos)
        out = {}
        for q in pos:
            k = (q[0] % 2, q[1] % 2, q[0] in (lo0, hi0), q[1] in (lo1, hi1)); out[k] = out.get(k, 0) + 1
        return out
    return None

KEYS = ['local type', 'parities and border', 'interaction degree', 'coordinate parities']

# ---------------------------------------------------------------- the constructions
def c_group_fit(ctx, ob, reg, deadline):
    from .partition import multiplicative_conjecture
    d = _data(reg, 'product structure'); data = d.get('counts'); p = d.get('param')
    if not data or p is None: return dict(ok=False, note='no exact counts in the witness')
    spec, P = ctx['spec'], ctx['P']
    for key in KEYS:
        if time.time() > deadline: break
        log = []
        pred = multiplicative_conjecture(data, lambda n, key=key: key_classes(spec, dict(P, **{p: n}), key), P[p], log)
        ctx['log'].extend(f'  [{key}] ' + l.strip() for l in log)
        if pred is not None:
            return dict(ok=True, note=f'exponents explained over classes grouped by {key}',
                        cand=('pattern', pred, f'multiplicative law over position classes (grouped by {key}), from the product-structure witness'))
    return dict(ok=False, note='no key gives classes that explain the exponents under the evidence standard')

def c_describe_exponents(ctx, ob, reg, deadline):
    from .partition import factor
    from .verbs import describe_by_linear_relation
    d = _data(reg, 'product structure'); data = d.get('counts'); p = d.get('param')
    if not data: return dict(ok=False, note='no sequence')
    fs = {k: factor(v) for k, v in data.items() if isinstance(v, int) and v > 0}
    primes = sorted({q for f in fs.values() for q in f})
    preds = {}
    for q in primes:
        r = describe_by_linear_relation({k: f.get(q, 0) for k, f in fs.items()}, min(deadline, time.time() + 3))
        if not r: return dict(ok=False, note=f'the exponent of {q} is not described')
        preds[q] = r[1]
    target = ctx['P'].get(p)
    try:
        v = 1
        for q, f in preds.items():
            e = f(target)
            if e.denominator != 1 or e < 0: return dict(ok=False, note='an exponent is not a whole number')
            v *= q ** int(e)
    except Exception as e: return dict(ok=False, note=repr(e)[:80])
    return dict(ok=True, note='every exponent sequence is described', cand=('pattern', v, 'product of primes with described exponent sequences'))

def _separator_candidates(c):
    degs = [len(r) for r in c.rel]; ds = sorted(set(degs))
    out = [('highest degree', {q for q, d in enumerate(degs) if d == ds[-1]})]
    if len(ds) > 2: out.append(('top third of degrees', {q for q, d in enumerate(degs) if d >= ds[-max(1, len(ds) // 3)]}))
    # constraints whose environment has all-odd coordinates: a parity class (level-2 key on the constraint index)
    try:
        odd = {i for i, (b, env) in enumerate(c.cons) if env and all(isinstance(t, int) and t % 2 == 1 for t in list(env.values())[0])}
        if odd: out.append(('all-odd positions', odd))
    except Exception: pass
    return out

def c_separator(ctx, ob, reg, deadline):
    """Decide a separator class first (restrict), let the rest split (separate + repeat), count the parts (collect,
    combine). Adopted only if, on small sizes, it gives the same exact counts more cheaply (measured)."""
    from .partition import count_by_parts, Counter
    spec, P = ctx['spec'], ctx['P']
    d = _data(reg, 'product structure') or _data(reg, 'near split'); p = d.get('param') or (spec.numeric_params() or [None])[0]
    if p is None: return dict(ok=False, note='no size constant')
    sizes = [n for n in range(3, 7)]
    best = None
    try: c0 = Counter(spec, dict(P, **{p: sizes[-1]}), time.time() + 5)
    except Exception: return dict(ok=False, note='the counter cannot read this condition')
    names = [n for n, _ in _separator_candidates(c0)]
    def cost(sepname):
        tot = 0.0; vals = []
        for n in sizes:
            if time.time() > deadline: return None, None
            t = time.time()
            def sepf(c, sepname=sepname):
                return dict(_separator_candidates(c)).get(sepname, set())
            try: v, _ = count_by_parts(spec, dict(P, **{p: n}), min(deadline, time.time() + 30), separator=None if sepname is None else sepf)
            except Exception: return None, None
            tot += time.time() - t; vals.append(v)
        return tot, vals
    base, bvals = cost(None)
    if base is None: return dict(ok=False, note='baseline did not finish on the small sizes')
    for nm in names:
        t, vals = cost(nm)
        if t is None: continue
        ctx['log'].append(f'  separator "{nm}": {t:.2f} s against {base:.2f} s on sizes {sizes}; counts {"agree" if vals == bvals else "DISAGREE"}')
        if vals == bvals and t < 0.7 * base and (best is None or t < best[1]): best = (nm, t)
    if not best: return dict(ok=False, note='no separator class made counting cheaper on the small sizes')
    nm = best[0]
    ctx['set_counter'](lambda c, nm=nm: dict(_separator_candidates(c)).get(nm, set()), nm)
    return dict(ok=True, note=f'deciding "{nm}" first counts {base / best[1]:.1f}x faster on the small sizes (same counts): adopted')

def c_interface(ctx, ob, reg, deadline):
    from .partition import count_by_parts, count_by_interface
    spec, P = ctx['spec'], ctx['P']; d = _data(reg, 'product structure'); p = d.get('param')
    if p is None: return dict(ok=False, note='no size constant')
    tb = ti = 0.0
    for n in range(3, 6):
        if time.time() > deadline: return dict(ok=False, note='out of time')
        t = time.time()
        try: a, _ = count_by_parts(spec, dict(P, **{p: n}), time.time() + 30)
        except Exception: return dict(ok=False, note='baseline failed')
        tb += time.time() - t; t = time.time()
        try: b, _ = count_by_interface(spec, dict(P, **{p: n}), time.time() + 30)
        except Exception: return dict(ok=False, note='residual classes failed')
        ti += time.time() - t
        if a != b: return dict(ok=False, note='counts disagree')
    if ti < 0.7 * tb:
        ctx['set_counter']('interface', 'residual classes'); return dict(ok=True, note=f'residual classes {tb / max(ti, 1e-3):.1f}x faster: adopted')
    return dict(ok=False, note=f'residual classes not cheaper ({ti:.2f} s against {tb:.2f} s)')

def c_inverse(ctx, ob, reg, deadline):
    from .general import describe_by_inverse
    d = _data(reg, 'no description'); seq = d.get('seq'); p = d.get('param')
    if not seq: return dict(ok=False, note='no sequence')
    r = describe_by_inverse(seq, deadline)
    if not r: return dict(ok=False, note='not monotone, or the counting function is not described')
    try: v = r[1](ctx['P'][p])
    except Exception as e: return dict(ok=False, note=repr(e)[:60])
    return dict(ok=True, note=r[0], cand=('pattern', v, 'inverse description: ' + r[0]))

def c_conjecture(ctx, ob, reg, deadline):
    from .conjecture import conjecture
    d = _data(reg, 'no description'); seq = d.get('seq'); p = d.get('param')
    if not seq: return dict(ok=False, note='no sequence')
    cj = conjecture(seq, ctx['library'], deadline, ctx['log'])
    if not cj: return dict(ok=False, note='no conjecture from named sequences survived')
    try: v = cj[1](ctx['P'][p])
    except Exception as e: return dict(ok=False, note=repr(e)[:60])
    return dict(ok=True, note=cj[0], cand=('pattern', v, 'conjecture from named sequences: ' + cj[0]))

def c_refine(ctx, ob, reg, deadline):
    from .concepts import sufficient_summaries
    spec, P = ctx['spec'], ctx['P']; p = _data(reg, 'insufficient information').get('param') or (spec.numeric_params() or [None])[0]
    if p is None: return dict(ok=False, note='no constant')
    log = []
    found = sufficient_summaries(spec, P, p, deadline, log, library=ctx['library'], cap=20000)
    ctx['log'].extend('  ' + l for l in log)
    return dict(ok=bool(found), note=(found[0]['definition'] if found else 'still insufficient'))

def c_orbits(ctx, ob, reg, deadline):
    from .symmetry import symmetry_stage
    from . import spaces as SP
    S = ctx['spec'].space(ctx['P'])
    if (len(S.ground) if isinstance(S, SP.Subsets) else len(S.domain) if isinstance(S, SP.Functions) else 0) > 2000:
        return dict(ok=False, note='the stated instance is too large for orbit search (the symmetry was detected on a small one)')
    log = []; cs = symmetry_stage(ctx['spec'], ctx['P'], deadline, log)
    ctx['log'].extend('  ' + l for l in log)
    if not cs: return dict(ok=False, note='no orbit family gave a valid object')
    better = max if ctx['spec'].kind == 'max' else min
    b = better(cs, key=lambda c: c[1])
    return dict(ok=True, note=f'best orbit family value {b[1]}', cand=b[:3])

def c_rivals(ctx, ob, reg, deadline):
    from .general import resolve_rivals
    d = _data(reg, 'rival disagreement')
    if not d.get('rivals'): return dict(ok=False, note='no rivals recorded')
    log = []
    v = resolve_rivals(d['rivals'], d['target'], d['compute'], d['sizes'], deadline, log, budget_each=20.0)
    ctx['log'].extend(log)
    if v is None: return dict(ok=False, note='the rivals still disagree')
    return dict(ok=True, note='rivals settled', cand=('pattern', v, 'the surviving rival explanation, after a discriminating case was computed'))

CONSTRUCTIONS = {
    'group positions by a key, then fit exponents over the classes': c_group_fit,
    'describe each exponent sequence': c_describe_exponents,
    'separator classes from the interaction graph, decided first': c_separator,
    'residual classes (interface)': c_interface,
    'inverse description': c_inverse,
    'conjecture from named sequences': c_conjecture,
    'refine the summary on its conflicting fibres': c_refine,
    'orbit languages under subgroups': c_orbits,
    'compute the most even splitting case': c_rivals,
}

def work(ctx, reg, deadline):
    """Meet the open obligations: learned constructions first; record every attempt as a link. Returns candidates."""
    out = []
    for ob in reg.open_obligations():
        if time.time() > deadline: break
        ctx['log'].append(f'Obligation "{ob["name"]}" (from witnesses {ob["requires"]}): {ob["statement"]}')
        order = reg.ranked_constructions(ob)
        for g in reg.general_offers():                       # constructions transferred by general links
            if g in CONSTRUCTIONS and g not in order: order.append(g)
        met = False
        for cname in order:
            if time.time() > deadline: break
            f = CONSTRUCTIONS.get(cname)
            if f is None: continue
            try: r = f(ctx, ob, reg, min(deadline, time.time() + max(5.0, (deadline - time.time()) / 2)))
            except Exception as e: r = dict(ok=False, note=f'error {e!r}'[:100])
            reg.record(ob, cname, r['ok'])
            ctx['log'].append(f'  construction "{cname}": ' + ('met' if r['ok'] else 'not met') + f' ({r["note"]})')
            if r.get('cand'): out.append(r['cand'])
            if r['ok']: met = True; break
        reg.done.add(ob['name'])
        if not met: reg.emit('obligation unmet', dict(obligation=ob['name']), origin='construction search')
    return out
