"""V113 · the general machinery from the notes, in one place.

A1/A2 Witness rules (V76, V91, V65, V98): each certificate or witness the run produces boosts, escalates or eliminates
      tasks. An elimination needs a certificate; an uncertified failure only escalates (more time, or the next
      suggested operation).
A3    Operations generated from a certificate (V99): when no relation describes a sequence, the certificate generates
      inverse descriptions (D5) and prunes transforms that cannot help.
A4    Push a witness to its boundary case (V97): an accepted description is also checked at the smallest sizes it was
      not fitted on, and is labelled "from n >= k" if it fails there.
A5/D4/F2 Rival explanations (V56, V100, V82): all descriptions that fit are kept. When their predictions at the stated
      size differ, the engine computes the small case that splits them most evenly and keeps the survivors. If rivals
      still disagree, it abstains: the pattern is not offered as an answer.
D3    Lost information: an insufficient summary is recorded as a certificate, and summary-based reformulation is
      eliminated for that problem.
D5    Naming by inverse (V103): a monotone sequence is described through its counting function.
D6    Acceptance only on strict improvement (V101), inside name_anything.
E2    Representation invariants (N148): named quantities are tested under the symmetries found.
E3    Cheap transformation discovery (N150): the interaction graph (components, degrees, bipartiteness, spectral
      gap) suggests moves: components suggest a product, bipartite suggests a two-class summary.
E5    Structural profile (guide §5): a record of separate measures.
F1    Implications between conditions (V79b): A implies B on every small object, so B is redundant given A there.
F3    Intermediate questions (V59–V60): for an optimum, the best value with each element forced in.
H2    Transformations of the constants that preserve the answer (V32).
H3    Constants the answer does not depend on (V37).
H4    When two constants are one object (V55; dev log #3): the answer depends only on their sum, product, maximum or
      minimum on a two-constant table.
"""
import itertools, math, random, time
from fractions import Fraction as Fr

# ---------------------------------------------------------------- A1/A2 · witness rules
RULES = [
    # (pattern in the report, task name prefix, factor, kind, reason)
    ('no small combination of local types', 'count by parts', 1.0, 'escalate', 'the multiplicative conjecture needs more sizes'),
    ('more than', 'interface', 0.0, 'eliminate', 'residual classes exploded (certificate)'),
    ('certified optimum of this family', 'symmetry', 0.0, 'eliminate', 'the symmetric family was searched exhaustively (certificate)'),
    ('certificate of insufficiency', 'summary', 0.0, 'eliminate', 'lost information: no summary in the grammar is sufficient (certificate)'),
    ('Monotone', 'full', 1.5, 'boost', 'monotone condition: the learning loop applies'),
    ('Probing: complete', 'full', 1.5, 'boost', 'probing found the forbidden configurations'),
    ('predicted to take', 'small', 0.0, 'eliminate', 'the next small case costs more than the time left (cost certificate)'),
]

def apply_rules(lines, names, G, notes):
    """Adjust the gain tables G (one per task name) by the witness rules that fire on the report so far."""
    text = '\n'.join(lines)
    for pat, prefix, factor, kind, why in RULES:
        if pat in text:
            for i, nm in enumerate(names):
                if nm.startswith(prefix):
                    G[i] = [g * factor for g in G[i]]
                    note = f'{kind} {nm}: {why}'
                    if note not in notes: notes.append(note)
    return G

# ---------------------------------------------------------------- A5 / D4 / F2 · rival explanations
def all_relations(seq, deadline, limit=4):
    """Several verb relations that fit (different piece sets), each with its predictor."""
    from .verbs import describe_by_linear_relation
    import psolve.verbs as V
    out = []; seen = set()
    for ms in (1, 2, 3, 4):
        for mp in (0, 1, 2):
            if time.time() > deadline or len(out) >= limit: return out
            r = describe_by_linear_relation(seq, deadline, max_shift=ms, max_power=mp)
            if r and r[0] not in seen: seen.add(r[0]); out.append(r)
    return out

def resolve_rivals(rivals, target, compute, sizes_known, deadline, log, budget_each=5.0):
    """rivals: [(name, predictor)]. Keep the rivals consistent with new small cases chosen to split them most evenly
    (F2); return the survivors' common prediction, or None (abstain)."""
    def preds_at(n):
        out = {}
        for nm, f in rivals:
            try: out[nm] = f(n)
            except Exception: out[nm] = None
        return out
    alive = list(rivals)
    for _ in range(4):
        vals = preds_at(target)
        live_vals = {str(vals[nm]) for nm, _ in alive}
        if len(live_vals) <= 1: break
        best_n, best_split = None, None
        for n in range(max(sizes_known) + 1, max(sizes_known) + 6):
            pv = preds_at(n); groups = {}
            for nm, _ in alive: groups.setdefault(str(pv[nm]), []).append(nm)
            split = max(len(g) for g in groups.values())          # smaller largest group = more even split
            if len(groups) > 1 and (best_split is None or split < best_split): best_n, best_split = n, split
        if best_n is None or time.time() > deadline: break
        val = compute(best_n, min(budget_each, deadline - time.time()))
        if val is None: break
        sizes_known = sorted(set(sizes_known) | {best_n})
        before = len(alive)
        alive = [(nm, f) for nm, f in alive if str(preds_at(best_n)[nm]) == str(val)]
        log.append(f'  Rival explanations: computed size {best_n} (it splits the rivals most evenly); {before} -> {len(alive)} survive')
        if not alive: return None
    vals = {str(preds_at(target)[nm]) for nm, _ in alive}
    if len(vals) == 1 and alive: return preds_at(target)[alive[0][0]]
    log.append(f'  Rival explanations still disagree at the stated size ({len(vals)} different predictions): abstaining')
    return None

# ---------------------------------------------------------------- D5 · naming by inverse
def describe_by_inverse(seq, deadline):
    """A non-decreasing integer sequence a(n) described through its counting function c(v) = #{n : a(n) <= v}."""
    from .verbs import describe_by_linear_relation
    ks = sorted(seq)
    vals = [seq[k] for k in ks]
    if len(vals) < 8 or not all(isinstance(v, int) for v in vals) or any(b < a for a, b in zip(vals, vals[1:])): return None
    lo, hi = vals[0], vals[-1]
    if hi - lo > 400 or hi == lo: return None
    cnt = {v: sum(1 for x in vals if x <= v) + (ks[0]) for v in range(lo, hi + 1)}
    r = describe_by_linear_relation(cnt, deadline)
    if not r: return None
    cf = r[1]
    def pred(n):
        v = lo
        while cf(v) < n + 1 - 0 and v < 10 ** 7: v += 1
        return v
    return f'the inverse of the counting function, where {r[0]}', pred

# ---------------------------------------------------------------- E3 / E5 · interaction graph and structural profile
def interaction_profile(spec, P):
    """Graph of constraints sharing elements (when the condition can be read that way). Returns a dict of measures."""
    try:
        from .partition import Counter
        c = Counter(spec, P, time.time() + 3)
    except Exception:
        return None
    m = len(c.cons); rel = c.rel
    deg = [len(r) for r in rel]
    adj = {i: set() for i in range(m)}
    owners = {}
    for i, r in enumerate(rel):
        for e in r: owners.setdefault(e, []).append(i)
    for e, qs in owners.items():
        for a in qs:
            for b in qs:
                if a != b: adj[a].add(b)
    comp = 0; seen = set(); colour = {}; bip = True
    for i in range(m):
        if i in seen: continue
        comp += 1; stack = [i]; colour[i] = 0; seen.add(i)
        while stack:
            u = stack.pop()
            for v in adj[u]:
                if v not in seen: seen.add(v); colour[v] = 1 - colour[u]; stack.append(v)
                elif colour[v] == colour[u]: bip = False
    gap = None
    try:
        import numpy as np
        if 0 < m <= 400:
            A = np.zeros((m, m))
            for u, vs in adj.items():
                for v in vs: A[u, v] = 1
            L = np.diag(A.sum(1)) - A
            ev = sorted(np.linalg.eigvalsh(L)); gap = round(float(ev[1]), 4) if m > 1 else None
    except Exception: pass
    suggestions = []
    if comp > 1: suggestions.append('several components: count each and multiply')
    if bip: suggestions.append('bipartite interaction: try a two-class summary (the two sides)')
    if gap is not None and gap < 0.05: suggestions.append('small spectral gap: the interaction nearly splits; look for a cut')
    return dict(elements=len(c.E), constraints=m, max_degree=max(deg, default=0), mean_degree=round(sum(deg) / max(1, m), 2),
                components=comp, bipartite=bip, spectral_gap=gap, free_elements=len(c.E) - len(owners), suggestions=suggestions)

# ---------------------------------------------------------------- F1 · implications between conditions
def implications(spec, P, p, deadline, log, cap=20000):
    from .concepts import _conjunct_paths, _objects
    from . import terms as TM
    if getattr(spec, 'cond_term', None) is None: return []
    cs = [(pth, c) for pth, c in _conjunct_paths(spec.cond_term, depth=1) if pth]
    if len(cs) < 2: return []
    fs = [(TM.show(c)[:80], TM.fast(c)) for _, c in cs]
    objs = []
    for n in range(1, 8):
        if time.time() > deadline: break
        Q = dict(P, **{p: n})
        try: xs, S = _objects(spec, Q, cap, deadline)
        except Exception: continue
        if xs: objs.append((Q, xs))
        if len(objs) >= 2: break
    if not objs: return []
    vn = spec.var_name; out = []
    for (na, fa), (nb, fb) in itertools.permutations(fs, 2):
        if time.time() > deadline: break
        ok = True; used = 0
        for Q, xs in objs:
            for x in xs:
                env = dict(Q, **{vn: x})
                try:
                    if fa(env):
                        used += 1
                        if not fb(env): ok = False; break
                except Exception: ok = False; break
            if not ok: break
        if ok and used >= 5: out.append((na, nb, used))
    for a, b, u in out[:4]: log.append(f'Implication: "{a}" implies "{b}" on every small object ({u} objects): the second is redundant given the first there')
    return out

# ---------------------------------------------------------------- F3 · intermediate questions
def intermediate_questions(spec, P, p, deadline, log):
    """For an optimum at a small size: the best value with each element forced in. Equal values for all elements
    suggest symmetry; a set of elements forced out of every optimum is named."""
    from .concepts import _objects
    if spec.kind not in ('max', 'min'): return None
    for n in range(4, 1, -1):
        Q = dict(P, **{p: n})
        try: xs, S = _objects(spec, Q, 30000, deadline)
        except Exception: continue
        if not xs: continue
        from . import spaces as SP
        if not isinstance(S, SP.Subsets): return None
        good = [(x, spec.val(x, Q)) for x in xs if spec.holds(x, Q)]
        if not good: return None
        better = max if spec.kind == 'max' else min
        best = better(v for _, v in good)
        per = {e: better((v for x, v in good if e in x), default=None) for e in S.ground}
        never = [e for e, v in per.items() if v is None or v != best]
        vals = {v for v in per.values() if v is not None}
        if len(vals) == 1: log.append(f'Intermediate question (size {n}): forcing any single element in gives the same optimum {best}: the elements look alike')
        else: log.append(f'Intermediate question (size {n}): {len(never)} of {len(per)} elements are in no optimal object')
        return dict(size=n, optimum=best, distinct_values=len(vals), never_optimal=len(never))
    return None

# ---------------------------------------------------------------- H2 / H3 / H4 · the constants
def constants_analysis(spec, P, answer_at, deadline, log):
    """answer_at(Q, seconds) -> value or None. Uses a small table of the numeric constants."""
    nps = [k for k in spec.numeric_params()]
    out = {}
    if not nps: return out
    rng_vals = range(1, 5)
    # H3: does the answer depend on each constant (others at small values)?
    base = {k: min(P[k], 3) for k in nps}
    for k in nps:
        vals = []
        for v in rng_vals:
            if time.time() > deadline: return out
            vals.append(answer_at(dict(P, **dict(base, **{k: v})), 2.0))
        if None not in vals and len(set(map(str, vals))) == 1 and len(nps) > 1:
            log.append(f'Forgettable constant: the answer does not change with {k} on small values {list(rng_vals)} (others small)')
            out.setdefault('forgettable', []).append(k)
    if len(nps) < 2: return out
    a, b = nps[0], nps[1]; T = {}
    for i in rng_vals:
        for j in rng_vals:
            if time.time() > deadline: break
            T[(i, j)] = answer_at(dict(P, **dict(base, **{a: i, b: j})), 2.0)
    if any(v is None for v in T.values()) or len(T) < 9: return out
    # H2: swapping the two constants preserves the answer
    if all(str(T[(i, j)]) == str(T[(j, i)]) for i in rng_vals for j in rng_vals if (j, i) in T):
        log.append(f'Preserved transformation: swapping {a} and {b} does not change the answer (small table)')
        out['symmetric'] = (a, b)
    # H4: the answer depends only on a combination of the two constants
    for nm, f in [('sum', lambda i, j: i + j), ('product', lambda i, j: i * j), ('maximum', max), ('minimum', min)]:
        fib = {}
        ok = True
        for (i, j), v in T.items():
            k_ = f(i, j)
            if k_ in fib and str(fib[k_]) != str(v): ok = False; break
            fib[k_] = v
        if ok and len(fib) < len(T):
            log.append(f'One object: the answer depends on {a} and {b} only through their {nm} (small table); a merged constant is named')
            out['merged'] = (nm, a, b)
            break
    return out
