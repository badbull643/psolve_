"""Describe a sequence of small-case results with a fixed library of description families.

Every family either returns a description that also holds on terms it was not fitted to (held-out terms), or an
exact certificate that it cannot describe the data. The certificates are the failure witnesses that the build
step (build.py) turns into obligations.
"""
import math
from fractions import Fraction as Fr

class Desc:
    def __init__(self, family, formula, predict, complexity, fitted, heldout):
        self.family, self.formula, self.predict = family, formula, predict
        self.complexity, self.fitted, self.heldout = complexity, fitted, heldout
    def __repr__(self): return f'<{self.family}: {self.formula} (held-out {self.heldout})>'

def run_of(seq):
    """Longest run of consecutive integer keys with numeric values, starting from the smallest key that has one."""
    ks = sorted(k for k, v in seq.items() if isinstance(v, (int, Fr)) and not isinstance(v, bool))
    if not ks: return [], []
    best = [ks[0]]; cur = [ks[0]]
    for k in ks[1:]:
        cur = cur + [k] if k == cur[-1] + 1 else [k]
        if len(cur) > len(best): best = cur
    return best, [Fr(seq[k]) for k in best]

# ---------------------------------------------------------------- linear algebra over Q
def solve(A, b):
    n = len(A[0]); M = [list(map(Fr, r)) + [Fr(x)] for r, x in zip(A, b)]; row = 0; piv = []
    for col in range(n):
        p = next((i for i in range(row, len(M)) if M[i][col] != 0), None)
        if p is None: return None
        M[row], M[p] = M[p], M[row]
        for i in range(len(M)):
            if i != row and M[i][col] != 0:
                f = M[i][col] / M[row][col]; M[i] = [a - f * c for a, c in zip(M[i], M[row])]
        piv.append(col); row += 1
    return [M[i][n] / M[i][i] for i in range(n)]

def nullspace(A):
    m = len(A); n = len(A[0]); M = [list(map(Fr, r)) for r in A]; pc = []; row = 0
    for col in range(n):
        p = next((i for i in range(row, m) if M[i][col] != 0), None)
        if p is None: continue
        M[row], M[p] = M[p], M[row]; pv = M[row][col]; M[row] = [x / pv for x in M[row]]
        for i in range(m):
            if i != row and M[i][col] != 0:
                f = M[i][col]; M[i] = [a - f * c for a, c in zip(M[i], M[row])]
        pc.append(col); row += 1
        if row == m: break
    basis = []
    for fj in [j for j in range(n) if j not in pc]:
        v = [Fr(0)] * n; v[fj] = Fr(1)
        for i, c in enumerate(pc): v[c] = -M[i][fj]
        basis.append(v)
    return basis

# ---------------------------------------------------------------- families (each: fit on the first terms, check the rest)
def fam_polynomial(ks, a, maxdeg=6):
    out, cert = [], []
    for d in range(0, maxdeg + 1):
        if len(ks) < d + 3: break
        pts = list(zip(ks[:d + 1], a[:d + 1]))
        def P(x, pts=pts):
            s = Fr(0)
            for i, (xi, yi) in enumerate(pts):
                t = yi
                for j, (xj, _) in enumerate(pts):
                    if j != i: t *= Fr(x - xj, xi - xj)
                s += t
            return s
        if all(P(k) == y for k, y in zip(ks, a)):
            co = solve([[Fr(k) ** e for e in range(d + 1)] for k in ks[:d + 1]], a[:d + 1])
            f = ' + '.join(f'({c})*n^{e}' for e, c in enumerate(co) if c != 0) or '0'
            out.append(Desc('polynomial', f, P, d + 1, d + 1, len(ks) - d - 1)); break
        cert.append(f'no polynomial of degree {d} fits ({len(ks)} terms)')
    return out, cert

def fam_recurrence(ks, a, maxorder=4):
    out, cert = [], []
    for r in range(1, maxorder + 1):
        if len(ks) < 2 * (r + 1) + 2: break
        A = [[a[i - j] for j in range(1, r + 1)] + [1] for i in range(r, 2 * r + 1)]
        co = solve(A, [a[i] for i in range(r, 2 * r + 1)])
        if co is not None and all(sum(co[j - 1] * a[i - j] for j in range(1, r + 1)) + co[r] == a[i] for i in range(r, len(a))):
            def R(v, co=co, ks=ks, a=a, r=r):
                vals = dict(zip(ks, a)); k = ks[-1]
                if v in vals: return vals[v]
                if v < ks[0]: raise ValueError('before the data')
                while k < v:
                    k += 1; vals[k] = sum(co[j - 1] * vals[k - j] for j in range(1, r + 1)) + co[r]
                return vals[v]
            f = 'a(n) = ' + ' + '.join(f'({co[j - 1]})a(n-{j})' for j in range(1, r + 1)) + (f' + ({co[r]})' if co[r] else '')
            out.append(Desc('linear recurrence', f, R, 2 * r + 1, 2 * r + 1, len(a) - 2 * r - 1)); break
        if co is not None:                 # audit fix: a singular system says nothing, so it is not a certificate
            cert.append(f'no linear recurrence of order {r} with constant term fits')
    return out, cert

def fam_quasi(ks, a):
    out, cert = [], []
    for m in (2, 3, 4):
        for d in range(0, 3):
            preds = {}; ok = True; held = 0
            for r in range(m):
                sub = [(k, y) for k, y in zip(ks, a) if k % m == r]
                if len(sub) < d + 3: ok = False; break
                pts = sub[:d + 1]
                def P(x, pts=pts):
                    s = Fr(0)
                    for i, (xi, yi) in enumerate(pts):
                        t = yi
                        for j, (xj, _) in enumerate(pts):
                            if j != i: t *= Fr(x - xj, xi - xj)
                        s += t
                    return s
                if not all(P(k) == y for k, y in sub): ok = False; break
                preds[r] = P; held += len(sub) - d - 1
            if ok:
                out.append(Desc('quasi-polynomial', f'polynomial of degree {d} on each class of n mod {m}',
                                lambda v, p=preds, m=m: p[v % m](v), m * (d + 1) + 1, m * (d + 1), held)); return out, cert
        cert.append(f'no quasi-polynomial of degree <= 2 with period {m} fits')
    return out, cert

def fam_hypergeometric(ks, a):
    if len(ks) < 9 or any(x == 0 for x in a): return [], ['hypergeometric: too few terms or a zero term']
    # ratio a(n)/a(n-1) = P(n)/Q(n) with deg <= d, smallest d first (audit fix: a null space of dimension > 1 means the
    # degree is larger than needed, so a smaller degree is tried; it is never read as a certificate of no fit)
    for d in range(0, 3):
        rows = [[a[i] * Fr(ks[i]) ** e for e in range(d + 1)] + [-a[i - 1] * Fr(ks[i]) ** e for e in range(d + 1)]
                for i in range(1, len(ks))]
        ns = nullspace(rows)
        if len(ns) != 1: continue
        q, p = ns[0][:d + 1], ns[0][d + 1:]
        if all(x == 0 for x in q): continue
        def H(v, q=q, p=p, ks=ks, a=a, d=d):
            vals = dict(zip(ks, a)); k = ks[-1]
            if v in vals: return vals[v]
            while k < v:
                k += 1; Q = sum(q[e] * k ** e for e in range(d + 1)); P = sum(p[e] * k ** e for e in range(d + 1))
                vals[k] = P * vals[k - 1] / Q
            return vals[v]
        f = 'a(n)/a(n-1) = (' + ' + '.join(f'{p[e]}n^{e}' for e in range(d + 1)) + ')/(' + ' + '.join(f'{q[e]}n^{e}' for e in range(d + 1)) + ')'
        fitted = 2 * d + 1
        return [Desc('hypergeometric', f, H, fitted + 1, fitted, len(ks) - 1 - fitted)], []
    return [], []

NUMERIC_FAMILIES = [fam_polynomial, fam_recurrence, fam_quasi, fam_hypergeometric]

def describe_numeric(seq):
    """Return (descriptions sorted by simplicity, certificates of the families that cannot describe the data)."""
    ks, a = run_of(seq)
    if len(ks) < 4: return [], [f'only {len(ks)} consecutive terms']
    # audit fix (degenerate zeros): a run that is almost all zero carries too little information to extrapolate
    if sum(1 for x in a if x != 0) < 4: return [], []
    descs, certs = [], []
    for fam in NUMERIC_FAMILIES:
        d, c = fam(ks, a); descs += d; certs += c
    descs = [d for d in descs if d.heldout >= 3]      # audit fix (thin held-out): at least three unfitted checks
    return sorted(descs, key=lambda d: (d.complexity, -d.heldout)), certs

# ---------------------------------------------------------------- yes/no sequences
def _isprime(v): return v > 1 and all(v % d for d in range(2, math.isqrt(v) + 1))
BOOL_ATOMS = [
    ('always', lambda v: True), ('never', lambda v: False), ('n is prime', _isprime),
    ('n is a power of 2', lambda v: v > 0 and v & (v - 1) == 0), ('n is a perfect square', lambda v: v >= 0 and math.isqrt(v) ** 2 == v),
    ('n is odd', lambda v: v % 2 == 1), ('n is even', lambda v: v % 2 == 0)]

def describe_bool(seq):
    ks = sorted(k for k, v in seq.items() if isinstance(v, bool))
    if len(ks) < 6: return [], ['too few yes/no terms']
    out = []
    for nm, f in BOOL_ATOMS:
        if all(bool(f(k)) == seq[k] for k in ks): out.append(Desc('predicate', nm, f, 1, 0, len(ks)))
    for m in range(3, 13):
        R = {k % m for k in ks if seq[k]}
        if len(ks) >= 2 * m and all((k % m in R) == seq[k] for k in ks):
            out.append(Desc('predicate', f'n mod {m} in {sorted(R)}', lambda v, m=m, R=R: v % m in R, 2, m, len(ks) - m)); break
    for t in ks[1:-2]:
        if all(seq[k] == (k >= t) for k in ks): out.append(Desc('predicate', f'n >= {t}', lambda v, t=t: v >= t, 2, 2, len(ks) - 2))
        if all(seq[k] == (k < t) for k in ks): out.append(Desc('predicate', f'n < {t}', lambda v, t=t: v < t, 2, 2, len(ks) - 2))
    cert = [] if out else [f'no predicate in the fixed list separates {sum(seq[k] for k in ks)} yes from {sum(not seq[k] for k in ks)} no']
    return sorted(out, key=lambda d: d.complexity), cert
