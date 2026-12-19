"""V110 · reformulation: named ideas restate the problem, and the restated problem is searched again.

Each reformulation carries a return obligation (V16, transport through definitions): on every small case the restated
problem must give the original's answer. A switch is made only when it is measured to pay (V20, certified switching
advantage): cost(original) > cost(restated) + cost of the transformation, on the small cases. The measurement is
empirical, not a proof, and the report says so.

1. **Dropping conditions named redundant.** The restated condition omits the conjuncts that changed no small-case
   answer. If it is cheaper and agrees on every small case, the full-size question is evaluated in the restated
   form.
2. **Two constants: a named summary as a new constant.** For a count, the small cases are tabulated by size and by the
   value v of a sufficient summary (the number of valid objects with z = v). Each column is a sequence; the verb
   relations describe the columns, and described columns are named and stored, so conjectures can use them.
3. **Templates as a search space.** Named witness templates from the library (other problems, or other constants)
   are built at this problem's size and scored as candidates, for a maximum or minimum.
"""
import copy, time
from . import terms as TM
from . import spaces as SP

def _restated(spec, cond):
    v = copy.copy(spec); f = TM.fast(cond); vn = spec.var_name
    v.cond_term = cond
    v.ok = lambda x, f=f, vn=vn, **Pq: bool(f(dict(Pq, **{vn: x})))
    v.holds = lambda x, Pq, f=f, vn=vn: bool(f(dict(Pq, **{vn: x})))
    return v

def _answer_small(spec, Q, deadline, cap=200000):
    S = spec.space(Q)
    try: n = S.size()
    except Exception: return None
    if n is None or n > cap: return None
    t = time.time(); good = []
    for x in S:
        if time.time() > deadline: return None
        if spec.holds(x, Q): good.append(x)
    if spec.kind == 'count': a = len(good)
    elif spec.kind in ('max', 'min'):
        vs = [spec.val(x, Q) for x in good]; a = (max(vs) if spec.kind == 'max' else min(vs)) if vs else None
    else: a = bool(good)
    return a, time.time() - t

def drop_redundant(spec, P, p, library, deadline, log):
    from .concepts import _conjunct_paths, _replace
    red = [e['definition'] for e in library if e.get('level') == 'name' and e.get('origin') == spec.name and e.get('kind') == 'redundant condition']
    if not red or getattr(spec, 'cond_term', None) is None: return None
    cond = spec.cond_term
    for pth, c in sorted(_conjunct_paths(cond, depth=1), key=lambda t: -len(t[0])):
        if pth and TM.show(c)[:120] in red: cond = _replace(cond, pth, TM.Node('const', True))
    v = _restated(spec, cond); t_orig = t_new = 0.0; agree = 0
    t_tr = time.time()
    for n in range(1, 12):
        if time.time() > deadline: break
        Q = dict(P, **{p: n})
        a = _answer_small(spec, Q, deadline); b = _answer_small(v, Q, deadline)
        if a is None or b is None: continue
        if a[0] != b[0]:
            log.append(f'Reformulation (drop redundant conditions): differs from the original at {p} = {n}; rejected (return obligation failed)')
            return None
        agree += 1; t_orig += a[1]; t_new += b[1]
    t_tr = 0.0                                                 # the transformation is a term rewrite, negligible
    if agree < 2:
        log.append('Reformulation (drop redundant conditions): fewer than two small cases to check the return obligation; not used'); return None
    if not t_orig > t_new + t_tr:
        log.append(f'Reformulation (drop redundant conditions): agrees on {agree} small cases but is not cheaper ({t_new:.3f} s against {t_orig:.3f} s); not switched')
        return None
    log.append(f'Reformulation (drop redundant conditions): agrees on {agree} small cases and is cheaper ({t_new:.3f} s against {t_orig:.3f} s): switched')
    return v

def summary_table(spec, P, p, library, deadline, log):
    """Two constants: (size, value of a named sufficient summary) -> number of valid objects; columns described."""
    from .concepts import generated_quantities, name_anything
    from .verbs import describe_by_linear_relation
    import random
    if spec.kind != 'count': return
    sums = [e for e in library if e.get('level') == 'name' and e.get('origin') == spec.name and e.get('kind') == 'sufficient summary'
            and isinstance(e.get('payload'), dict) and e['payload'].get('recipe')]
    if not sums: return
    rec = sums[0]['payload']['recipe']
    table = {}
    for n in range(1, 14):
        if time.time() > deadline: break
        Q = dict(P, **{p: n})
        try:
            S = spec.space(Q); size = S.size()
        except Exception: continue
        if size > 300000: break
        from .concepts import quantity_from_recipe
        q = quantity_from_recipe(S, spec, rec)
        if q is None: return
        row = {}
        for x in S:
            if time.time() > deadline: break
            if spec.holds(x, Q): v = q(x); row[v] = row.get(v, 0) + 1
        table[n] = row
    if len(table) < 6: return
    vals = sorted({v for r in table.values() for v in r}, key=repr)
    named = 0
    for v in vals[:4]:
        col = {n: table[n].get(v, 0) for n in table}
        d = describe_by_linear_relation(col, min(deadline, time.time() + 3))
        if d:
            terms = {}
            try:
                for k in range(min(col), min(col) + 40): terms[k] = str(d[1](k))
            except Exception: continue
            library.append(dict(name=f'{spec.name}:count with summary = {v}', formula=d[0], terms=terms, kind='named sequence',
                                definition=f'valid objects whose summary "{sums[0]["definition"]}" equals {v}, by size'))
            name_anything(library, f'{spec.name}: column summary={v}', 'two-constant column', d[0], origin=spec.name, type='Seq(Int)', facts=len(col), size=3)
            named += 1
    log.append(f'Two constants: table of (size, summary value) for sizes {sorted(table)}; {named} of {min(4, len(vals))} columns described and named')

def template_candidates(spec, P, p, library, deadline, log):
    """Named witness templates from the library, built at this problem's size and scored."""
    from .witness import _pred_atoms
    import itertools
    if spec.kind not in ('max', 'min'): return []
    temps = [e for e in library if e.get('kind') == 'witness template' and isinstance(e.get('payload'), dict) and e['payload'].get('pred')]
    if not temps: return []
    A = dict(_pred_atoms()); out = []
    try: S = spec.space(P)
    except Exception: return []
    if not isinstance(S, (SP.Functions, SP.Subsets)): return []
    univ = list(S.domain) if isinstance(S, SP.Functions) else list(S.ground)
    if len(univ) > 200000: return []
    for e in temps:
        if time.time() > deadline: break
        pl = e['payload']; names = pl['pred'].split(' and ')
        if not all(nm in A for nm in names): continue
        n = P.get(p)
        from .witness import _coords
        sel = [u for u in univ if _coords(u) is not None and all(A[nm](_coords(u), n) for nm in names)]
        try:
            if isinstance(S, SP.Functions):
                if pl.get('val') not in S.codomain or pl.get('default') not in S.codomain: continue
                x = SP.FrozenMap({u: (pl['val'] if u in sel else pl['default']) for u in univ}.items())
            else: x = frozenset(sel)
            if spec.holds(x, P): out.append(('search', spec.val(x, P), f'the named template {e["definition"]} from {e.get("origin")}, built at the stated size'))
        except Exception: continue
    if out: log.append(f'Templates as a search space: {len(out)} named templates from the library are valid here')
    return out
