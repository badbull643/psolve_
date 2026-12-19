"""When no description fits: certify why, derive the obligation, construct new descriptions aimed at it.

The construction grammar is a fixed set of verbs applied to the data itself (V26/V77 grammar):
  compare   differences, ratios
  collect   partial sums
  restrict  drop the first terms, or split by residue class
  transform divide by a growth sequence (n!, c^n, central binomials, n)
  combine   subtract a named sequence from the library
  reverse   undo any of the above, which is how a built description predicts the original sequence
Compositions go to depth 2. The last HOLD terms are hidden from the whole build step; a construction is accepted
only if it predicts them exactly. Every attempt is logged, so the report shows what was tried and why it failed.
The verbs and their order are Claude's design (recorded as such); which constructions are tried first is decided
by the failure witness computed from the data.
"""
import math, time
from fractions import Fraction as Fr
from .describe import describe_numeric, describe_bool, run_of, Desc, _isprime

HOLD = 2

# ---------------------------------------------------------------- transforms on {n: value}
class T:
    def __init__(self, name, verb, fwd, inv, cost):
        self.name, self.verb, self.fwd, self.inv, self.cost = name, verb, fwd, inv, cost

def _diff():
    def fwd(s):
        return {k: s[k] - s[k - 1] for k in s if k - 1 in s}
    def inv(s, pred):
        ks = sorted(s); k0 = ks[-1]
        def P(v):
            if v in s: return s[v]
            tot = s[k0]
            for k in range(k0 + 1, v + 1): tot += pred(k)
            return tot
        return P
    return T('differences a(n) - a(n-1)', 'compare', fwd, inv, 1)

def _psum():
    def fwd(s):
        ks = sorted(s); out = {}; tot = 0
        for k in ks: tot += s[k]; out[k] = tot
        return out
    def inv(s, pred): return lambda v: s[v] if v in s else pred(v) - pred(v - 1)
    return T('partial sums', 'collect', fwd, inv, 1)

def _ratio():
    def fwd(s):
        return {k: Fr(s[k]) / s[k - 1] for k in s if k - 1 in s and s[k - 1] != 0}
    def inv(s, pred):
        ks = sorted(s); k0 = ks[-1]
        def P(v):
            if v in s: return s[v]
            x = Fr(s[k0])
            for k in range(k0 + 1, v + 1): x *= pred(k)
            return x
        return P
    return T('ratios a(n) / a(n-1)', 'compare', fwd, inv, 2)

def _divide(name, g):
    def fwd(s): return {k: Fr(s[k]) / g(k) for k in s if g(k) != 0}
    def inv(s, pred): return lambda v: s[v] if v in s else pred(v) * g(v)
    return T(f'divide by {name}', 'transform', fwd, inv, 2)

def _subtract(name, terms):
    def fwd(s): return {k: s[k] - terms[k] for k in s if k in terms}
    def inv(s, pred): return lambda v: s[v] if v in s else pred(v) + terms[v]
    return T(f'subtract the library sequence "{name}"', 'combine', fwd, inv, 2)

def _drop(j):
    def fwd(s):
        ks = sorted(s); return {k: s[k] for k in ks[j:]}
    def inv(s, pred): return lambda v: s[v] if v in s else pred(v)
    return T(f'drop the first {j} terms', 'restrict', fwd, inv, j)

GROWTH = [('n!', lambda n: math.factorial(n) if n >= 0 else 0), ('2^n', lambda n: Fr(2) ** n), ('3^n', lambda n: Fr(3) ** n),
          ('C(2n, n)', lambda n: math.comb(2 * n, n) if n >= 0 else 0), ('n', lambda n: n)]

# ---------------------------------------------------------------- witnesses: how exactly does the data fail?
def witnesses(ks, a):
    w = {}
    pos = all(x > 0 for x in a)
    if pos and len(a) >= 4:
        r = [a[i] / a[i - 1] for i in range(1, len(a))]
        w['ratios'] = [float(x) for x in r[-4:]]
        dr = [r[i] - r[i - 1] for i in range(1, len(r))]
        w['ratio_growing'] = all(x > 0 for x in dr[-3:])                  # faster than any exponential: factorial-like
        w['ratio_settling'] = len(dr) >= 3 and abs(float(dr[-1])) < abs(float(dr[-3])) # approaching a constant: exponential-like
    w['alternating_parity'] = len(a) >= 6 and len({(k % 2, (x > a[i - 1]) if i else None) for i, (k, x) in enumerate(zip(ks, a)) if i}) == 2
    return w

def transform_by_name(name, library=()):
    """Rebuild a transform of the grammar from its name (used to replay verbs the engine has learned)."""
    fixed = {t.name: t for t in [_diff(), _psum(), _ratio(), _drop(1), _drop(2)] + [_divide(n, g) for n, g in GROWTH]}
    if name in fixed: return fixed[name]
    for e in library:
        if e.get('terms') and name == f'subtract the library sequence "{e["name"]}"':
            return _subtract(e['name'], {int(k): Fr(v) for k, v in e['terms'].items()})
    return None

def composite(names, library=()):
    """A learned verb: a composition of grammar transforms that once turned a failure into a description,
    reified as one step (fwd applies them in order; inv undoes them in reverse order)."""
    ts = [transform_by_name(n, library) for n in names]
    if any(t is None for t in ts): return None
    def fwd(s):
        for t in ts: s = t.fwd(s)
        return s
    def inv(s, pred):
        chain = []; cur = s
        for t in ts: chain.append(cur); cur = t.fwd(cur)
        for t, base in zip(reversed(ts), reversed(chain)): pred = t.inv(base, pred)
        return pred
    return T('learned verb [' + ' then '.join(names) + ']', 'learned', fwd, inv, 1)

def learned_verbs(library):
    return [c for c in (composite(e['plan'], library) for e in library if e.get('level') == 'verb' and e.get('plan')) if c]

def describe_with_learned(seq, library, describe, deadline):
    """Try the engine's learned verbs as single steps: transform, describe with the verb relations, map back."""
    ks, a = run_of(seq)
    if len(ks) < 6 + HOLD: return None
    data = dict(zip(ks, a)); vis = {k: data[k] for k in ks[:-HOLD]}; hold = ks[-HOLD:]
    for t in learned_verbs(library):
        if time.time() > deadline: return None
        try:
            cur = t.fwd(vis); r = describe(cur, deadline)
        except (ZeroDivisionError, ValueError, OverflowError, KeyError): continue
        if not r: continue
        pred = t.inv(vis, lambda v, r=r: r[1](v))
        try:
            if all(pred(k) == data[k] for k in hold): return t.name, pred, r[0]
        except Exception: continue
    return None

PRUNED = set()          # V113 A3: transforms a certificate has shown cannot help (set per problem by the caller)

def priorities(w, library):
    """Order the constructions by what the witness says the missing description must account for."""
    order = list(learned_verbs(library))            # the engine's own learned verbs come first
    if w.get('ratio_growing'): order += [_divide('n!', GROWTH[0][1]), _ratio(), _divide('C(2n, n)', GROWTH[3][1])]
    if w.get('ratio_settling'): order += [_ratio(), _divide('2^n', GROWTH[1][1]), _divide('3^n', GROWTH[2][1])]
    order += [_diff(), _psum(), _drop(1), _drop(2), _ratio()]
    order += [_divide(n, g) for n, g in GROWTH]
    order += [_subtract(e['name'], {int(k): Fr(v) for k, v in e['terms'].items()}) for e in library if e.get('terms')]
    seen = set(); out = []
    for t in order:
        if t.name not in seen and t.name not in PRUNED: seen.add(t.name); out.append(t)
    return out

def _names_of(t):
    if t.verb == 'learned': return t.name[len('learned verb ['):-1].split(' then ')
    return [t.name]

def build_numeric(seq, certs, library=(), deadline=None):
    """Return (description or None, log). The description predicts the original sequence."""
    ks, a = run_of(seq)
    log = dict(witness_certificates=list(certs), attempts=[])
    if len(ks) < 6 + HOLD:
        log['result'] = f'not enough terms to build and still hold out {HOLD} ({len(ks)})'; return None, log
    data = dict(zip(ks, a)); hold = ks[-HOLD:]; vis = {k: data[k] for k in ks[:-HOLD]}
    vk, va = run_of(vis)
    w = witnesses(vk, va); log['witness'] = w
    log['obligation'] = 'find a construction T from the grammar such that T(data) is described by a library family; accept only if it predicts the held-out terms'
    cands = priorities(w, library)
    plans = [[t] for t in cands] + [[t1, t2] for t1 in cands[:8] for t2 in cands[:8] if t1.name != t2.name]
    for plan in plans:
        if deadline and time.time() > deadline: log['result'] = 'out of time'; break
        cur = vis; chain = []
        try:
            for t in plan:
                chain.append(cur); cur = t.fwd(cur)
            ds, _ = describe_numeric(cur)
        except (ZeroDivisionError, ValueError, OverflowError):
            continue
        name = ' then '.join(t.name for t in plan)
        if not ds:
            log['attempts'].append(f'{name}: no family describes the result'); continue
        d = ds[0]; pred = d.predict
        for t, base in zip(reversed(plan), reversed(chain)): pred = t.inv(base, pred)
        try: good = all(pred(k) == data[k] for k in hold)
        except Exception: good = False
        if not good:
            log['attempts'].append(f'{name}: {d.family} fits but fails the held-out terms'); continue
        log['attempts'].append(f'{name}: accepted ({d.family}: {d.formula})')
        log['result'] = 'built'; log['plan'] = [n for t in plan for n in (_names_of(t))]
        return Desc('built', f'{name}, then {d.family}: {d.formula}', pred, d.complexity + sum(t.cost for t in plan),
                    d.fitted, d.heldout + HOLD), log
    log.setdefault('result', 'no construction in the grammar (depth 2) fits and predicts the held-out terms')
    return None, log

# ---------------------------------------------------------------- yes/no data: build a separating property of n
def _factor(n):
    f = {}; d = 2
    while d * d <= n:
        while n % d == 0: f[d] = f.get(d, 0) + 1; n //= d
        d += 1
    if n > 1: f[n] = f.get(n, 0) + 1
    return f

FEATURES = [
    ('number of prime factors with multiplicity', lambda n: sum(_factor(n).values()) if n > 1 else 0),
    ('number of distinct prime factors', lambda n: len(_factor(n)) if n > 1 else 0),
    ('largest prime factor', lambda n: max(_factor(n)) if n > 1 else 1),
    ('smallest prime factor', lambda n: min(_factor(n)) if n > 1 else 1),
    ('number of divisors', lambda n: sum(1 for d in range(1, n + 1) if n % d == 0) if n > 0 else 0),
    ('exponent of 2', lambda n: _factor(n).get(2, 0) if n > 1 else 0),
    ('exponent of 3', lambda n: _factor(n).get(3, 0) if n > 1 else 0),
    ('digit sum', lambda n: sum(map(int, str(abs(n))))),
    ('n', lambda n: n),
] + [(f'n mod {m}', (lambda m: lambda n: n % m)(m)) for m in range(2, 13)]

def _atoms(ks):
    for nm, f in FEATURES:
        vals = sorted({f(k) for k in ks})
        for c in vals:
            yield f'{nm} = {c}', (lambda f, c: lambda n: f(n) == c)(f, c), 1
            yield f'{nm} <= {c}', (lambda f, c: lambda n: f(n) <= c)(f, c), 1
            yield f'{nm} >= {c}', (lambda f, c: lambda n: f(n) >= c)(f, c), 1

def build_bool(seq, certs, deadline=None):
    ks = sorted(k for k, v in seq.items() if isinstance(v, bool) and k > 0)
    log = dict(witness_certificates=list(certs), attempts=[])
    if len(ks) < 6 + HOLD: log['result'] = 'too few terms'; return None, log
    hold = ks[-HOLD:]; vis = ks[:-HOLD]
    yes = [k for k in vis if seq[k]]; no = [k for k in vis if not seq[k]]
    log['witness'] = dict(yes=yes, no=no)
    log['obligation'] = 'find a property of n built from the feature grammar that is true exactly on the yes cases; accept only if it is right on the held-out cases'
    atoms = list(_atoms(vis))
    def accept(nm, f):
        if all(bool(f(k)) == seq[k] for k in vis) and all(bool(f(k)) == seq[k] for k in hold): return True
        return False
    for nm, f, c in atoms:
        if accept(nm, f):
            log['result'] = 'built'; log['attempts'].append(f'{nm}: accepted')
            return Desc('built predicate', nm, f, c, len(vis), HOLD), log
    good_yes = [(nm, f) for nm, f, c in atoms if all(f(k) for k in yes)]          # necessary conditions
    good_no = [(nm, f) for nm, f, c in atoms if not any(f(k) for k in no)]        # sufficient conditions
    for i, (n1, f1) in enumerate(good_yes):
        if deadline and time.time() > deadline: break
        for n2, f2 in good_yes[i + 1:]:
            g = (lambda f1, f2: lambda n: f1(n) and f2(n))(f1, f2)
            if accept('', g):
                log['result'] = 'built'; return Desc('built predicate', f'{n1} and {n2}', g, 2, len(vis), HOLD), log
    for i, (n1, f1) in enumerate(good_no):
        if deadline and time.time() > deadline: break
        for n2, f2 in good_no[i + 1:]:
            g = (lambda f1, f2: lambda n: f1(n) or f2(n))(f1, f2)
            if accept('', g):
                log['result'] = 'built'; return Desc('built predicate', f'{n1} or {n2}', g, 2, len(vis), HOLD), log
    log['result'] = 'no property of depth 2 in the feature grammar separates the cases'
    return None, log
