"""V110 · conjectures between named quantities, refined by counterexamples.

When no relation describes a sequence by itself, the engine conjectures that it is a combination of named sequences
from its library (sequences named on other problems, variants, or the two-constant tables below):
    a(n) = c0 + c1·n + sum of c_i · S_i(n)
fitted exactly on the visible terms. A conjecture is accepted only if it predicts every held-out term. When it fails,
the counterexample (the first held-out term it gets wrong) is recorded, and the conjecture is refined by adding
another named sequence, up to three. Each failure is kept as a certificate.
"""
import itertools, time
from fractions import Fraction as Fr

def _solve(rows, rhs):
    """Exact least-squares-free solve: Gaussian elimination on the square/overdetermined system, None if inconsistent."""
    m = [list(r) + [b] for r, b in zip(rows, rhs)]; nc = len(rows[0]); piv = []; r = 0
    for c in range(nc):
        p = next((i for i in range(r, len(m)) if m[i][c] != 0), None)
        if p is None: continue
        m[r], m[p] = m[p], m[r]; inv = 1 / m[r][c]; m[r] = [x * inv for x in m[r]]
        for i in range(len(m)):
            if i != r and m[i][c] != 0:
                f = m[i][c]; m[i] = [x - f * y for x, y in zip(m[i], m[r])]
        piv.append(c); r += 1
    if any(all(x == 0 for x in row[:-1]) and row[-1] != 0 for row in m): return None
    sol = [Fr(0)] * nc
    for i, c in enumerate(piv): sol[c] = m[i][-1]
    return sol

def conjecture(seq, library, deadline, log, hold=2, max_terms=3):
    ks = sorted(k for k, v in seq.items() if v is not None and not isinstance(v, bool))
    if len(ks) < 5 + hold: return None
    a = {k: Fr(seq[k]) for k in ks}; vis = ks[:-hold]; held = ks[-hold:]
    named = []
    for e in library:
        t = e.get('terms')
        if not t: continue
        try: tt = {int(k): Fr(v) for k, v in t.items()}
        except Exception: continue
        if all(k in tt for k in ks): named.append((e.get('name', '?'), tt))
    if not named: return None
    certs = []
    base = [('1', lambda k: Fr(1)), ('n', lambda k: Fr(k))]
    for size in range(1, max_terms + 1):
        for combo in itertools.combinations(named, size):
            if time.time() > deadline: return None
            cols = base + [(nm, (lambda tt: lambda k: tt[k])(tt)) for nm, tt in combo]
            if len(vis) < len(cols) + 1: continue
            sol = _solve([[f(k) for _, f in cols] for k in vis], [a[k] for k in vis])
            if sol is None: continue
            pred = lambda k, sol=sol, cols=cols: sum(c * f(k) for c, (_, f) in zip(sol, cols))
            bad = next((k for k in held if pred(k) != a[k]), None)
            if bad is None:
                text = ' + '.join(f'({c})·{nm}' for c, (nm, _) in zip(sol, cols) if c != 0) or '0'
                log.append(f'  Conjecture accepted: a(n) = {text}; it predicts the {hold} held-out terms'
                           + (f' (after {len(certs)} refuted conjectures)' if certs else ''))
                def full(k, sol=sol, combo=combo):
                    v = sol[0] + sol[1] * k
                    for c, (nm, tt) in zip(sol[2:], combo):
                        if k not in tt: raise KeyError(k)
                        v += c * tt[k]
                    return v
                return text, full
            certs.append(f'a(n) = combination of {[nm for nm, _ in combo]}: refuted at n = {bad}')
    if certs: log.append(f'  Conjectures from named sequences: {len(certs)} refuted by counterexamples (certificates kept), none accepted')
    return None
